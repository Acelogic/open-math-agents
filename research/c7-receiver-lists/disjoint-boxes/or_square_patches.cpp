// Exact exclusions for fitting matrices on the disjunctive square of C7.
// Build with c++ -O2 -std=c++17 or_square_patches.cpp -o or_square_patches.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <cstdlib>
#include <set>
#include <vector>

using Mask = std::uint64_t;
using Margin = std::array<int, 7>;
using Graph = std::vector<Mask>;  // Edges in this graph require a zero matrix entry.

static Mask bit(int i) { return Mask{1} << i; }
static int size(Mask s) { return __builtin_popcountll(s); }
static int first(Mask s) { return __builtin_ctzll(s); }

static Margin canonical(const Margin& p) {
    Margin best = p;
    for (int shift = 0; shift < 7; ++shift) {
        for (int sign : {-1, 1}) {
            Margin next;
            for (int j = 0; j < 7; ++j) next[j] = p[(shift+sign*j+7)%7];
            best = std::min(best, next);
        }
    }
    return best;
}

static std::set<Margin> margins(int rank, int order) {
    const int deficit = 14*rank-3*order;
    assert(deficit >= 0 && (order-2*deficit)%7 == 0);
    std::set<Margin> out;
    Margin d{};
    auto distribute = [&](auto&& self, int place, int left) -> void {
        if (place != 7) {
            for (int v = 0; v <= left; ++v) {
                d[place] = v;
                self(self, place+1, left-v);
            }
            return;
        }
        if (left) return;
        Margin p;
        for (int i=0; i<7; ++i) p[i]=(order-2*deficit)/7+d[(i+1)%7]+d[(i+2)%7];
        for (int v : p) if (v < 0 || v > 7) return;
        for (int i=0; i<7; ++i) assert(p[i]+p[(i+2)%7]+p[(i+4)%7]==2*rank-d[i]);
        out.insert(canonical(p));
    };
    distribute(distribute, 0, deficit);
    return out;
}

class Partition {
    std::array<int, 49> parent{};
public:
    explicit Partition(int n) { for(int i=0; i<n; ++i) parent[i]=i; }
    int root(int v) {
        while (v!=parent[v]) { parent[v]=parent[parent[v]]; v=parent[v]; }
        return v;
    }
    void unite(Mask s) {
        if (!(s & (s-1))) return;
        const int base=root(first(s));
        for (s &= s-1; s; s &= s-1) parent[root(first(s))]=base;
    }
};

// Every argument 'clique' in the callback is an independent set of the
// confusability graph. 'common' contains all its joint nonneighbors.
template<class Callback>
static void cliques(const Graph& g, int need, Mask choose, Mask common, Mask clique, Callback& f) {
    if (!need) { f(clique,common); return; }
    while (size(choose)>=need) {
        const int v=first(choose);
        choose &= choose-1;
        cliques(g,need-1,choose & g[v],common & g[v],clique | bit(v),f);
    }
}

static bool anchor_contradiction(const Graph& g, int rank) {
    const int n=static_cast<int>(g.size());
    const Mask all=bit(n)-1;
    std::vector<std::pair<Mask,Mask>> groups;
    std::vector<Mask> anchors;
    for (int k=1; k<=rank; ++k) {
        auto save=[&](Mask c, Mask common) {
            groups.emplace_back(c,common);
            if (k==rank) anchors.push_back(c);
        };
        cliques(g,k,all,all,0,save);
    }
    for (Mask anchor : anchors) {
        std::vector<Mask> allowed(n);
        for (int v=0; v<n; ++v) allowed[v]=anchor & ~g[v];
        bool changed=true;
        while (changed) {
            changed=false;
            for (auto [c,common] : groups) {
                Mask support=0;
                for (Mask x=c; x; x &= x-1) support |= allowed[first(x)];
                if (size(support)<size(c)) return true;
                if (size(support)!=size(c)) continue;
                for (Mask x=common; x; x &= x-1) {
                    Mask& a=allowed[first(x)];
                    if (!(a & support)) continue;
                    a &= ~support;
                    if (!a) return true;
                    changed=true;
                }
            }
        }
    }
    return false;
}

// Projective row and column lines coincide for all common neighbors in
// this graph of r-1 mutually orthogonal vertices. Quotient and repeat.
static bool folding_contradiction(Graph& g, int rank) {
    while (true) {
        const int n=static_cast<int>(g.size());
        const Mask all=bit(n)-1;
        Partition part(n);
        auto fold=[&](Mask,Mask common) { part.unite(common); };
        cliques(g,rank-1,all,all,0,fold);
        std::vector<int> ids(n,-1),group(n);
        int groups=0;
        for (int i=0; i<n; ++i) {
            const int root=part.root(i);
            if (ids[root]<0) ids[root]=groups++;
            group[i]=ids[root];
        }
        if (groups==n) return false;
        Graph next(groups);
        for (int i=0; i<n; ++i) {
            for (Mask x=g[i]; x; x &= x-1) {
                const int j=first(x);
                if (group[i]==group[j]) return true;
                next[group[i]] |= bit(group[j]);
            }
        }
        g.swap(next);
    }
}

static Graph nonedges(const std::vector<std::pair<int,int>>& points) {
    Graph g(points.size());
    for (int i=0; i<static_cast<int>(points.size()); ++i) {
        for (int j=0; j<i; ++j) {
            const int d=std::abs(points[i].first-points[j].first);
            const int e=std::abs(points[i].second-points[j].second);
            if (d!=1 && d!=6 && e!=1 && e!=6) { g[i] |= bit(j); g[j] |= bit(i); }
        }
    }
    return g;
}

struct Totals {
    std::uint64_t grids=0, after_fold=0, after_anchor=0;
};

class Grids {
    const int rank,order;
    std::vector<std::vector<unsigned char>> choices;
    std::vector<bool> permitted;
    Margin rows{},cols{},used{},seq{};
    Totals total;
    static int key(int a,int b,int c) { return (a*128+b)*128+c; }
    static int choice_key(int a,int b,int weight) { return (a*128+b)*8+weight; }
    void check() {
        ++total.grids;
        std::vector<std::pair<int,int>> points;
        for(int i=0; i<7; ++i) for(int j=0; j<7; ++j)
            if (seq[i] & bit(j)) points.emplace_back(2*i%7,2*j%7);
        assert(static_cast<int>(points.size())==order);
        Graph g=nonedges(points);
        if (folding_contradiction(g,rank)) return;
        ++total.after_fold;
        if (!anchor_contradiction(g,rank)) ++total.after_anchor;
    }
    void fill(int t) {
        if (t==7) {
            if (permitted[key(seq[5],seq[6],seq[0])] && permitted[key(seq[6],seq[0],seq[1])]) check();
            return;
        }
        const int a=t>=2?seq[t-2]:0, b=t>=1?seq[t-1]:0;
        for (int v : choices[choice_key(a,b,rows[t])]) {
            bool fits=true;
            for (int j=0; j<7; ++j) {
                const int h=used[j]+((v>>j)&1);
                if (h>cols[j] || h+6-t<cols[j]) { fits=false; break; }
            }
            if (!fits) continue;
            for (int j=0; j<7; ++j) used[j]+=(v>>j)&1;
            seq[t]=v;
            fill(t+1);
            for (int j=0; j<7; ++j) used[j]-=(v>>j)&1;
        }
    }
public:
    Grids(int r,int u):rank(r),order(u),choices(128*128*8),permitted(128*128*128,false) {
        int windows[128][7];
        for(int a=0; a<128; ++a) for(int j=0; j<7; ++j)
            windows[a][j]=size(a & (bit(j)|bit((j+1)%7)|bit((j+2)%7)));
        for(int a=0; a<128; ++a) for(int b=0; b<128; ++b) for(int c=0; c<128; ++c) {
            bool ok=true;
            for(int j=0; j<7; ++j) if(windows[a][j]+windows[b][j]+windows[c][j]>rank) { ok=false; break; }
            if(!ok) continue;
            permitted[key(a,b,c)]=true;
            choices[choice_key(a,b,size(c))].push_back(c);
        }
    }
    Totals run(const Margin& p,const Margin& q) {
        total={};
        for(int i=0; i<7; ++i) { rows[i]=p[2*i%7]; cols[i]=q[2*i%7]; }
        fill(0);
        return total;
    }
};

int main() {
    for (const auto& [rank,order] : std::array<std::pair<int,int>,3>{{{3,14},{4,18},{5,23}}}) {
        // Disjoint unit squares admit an explicit fitting matrix of the given rank.
        std::vector<std::pair<int,int>> control;
        for(int b=0; b<rank; ++b) for(int i=0; i<2; ++i) for(int j=0; j<2; ++j)
            control.emplace_back(2*(b/3)+i,2*(b%3)+j);
        Graph g=nonedges(control);
        assert(!folding_contradiction(g,rank) && !anchor_contradiction(g,rank));
        Graph impossible(rank+1);
        for(int i=0; i<=rank; ++i) impossible[i]=(bit(rank+1)-1)^bit(i);
        assert(folding_contradiction(impossible,rank));
        const auto profiles=margins(rank,order);
        Grids search(rank,order);
        Totals all;
        for(const auto& p:profiles) for(const auto& q:profiles) {
            if(q>p) continue;
            const auto result=search.run(p,q);
            std::cout<<"rank "<<rank<<" margins ";
            for(int x:p)std::cout<<x;
            std::cout<<' ';
            for(int x:q)std::cout<<x;
            std::cout<<" candidates "<<result.grids<<" after_fold "<<result.after_fold
                     <<" after_anchor "<<result.after_anchor<<'\n';
            all.grids+=result.grids;all.after_fold+=result.after_fold;all.after_anchor+=result.after_anchor;
        }
        assert(all.grids>0 && all.after_anchor==0);
        std::cout<<"rank "<<rank<<" excluded_order "<<order<<" total "<<all.grids
                 <<" after_fold "<<all.after_fold<<" after_anchor "<<all.after_anchor<<'\n';
    }
}
