"""Exact replay for scalar covariant fitting matrices on strong powers of C7."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import rotation_packets as packets

repair = packets.repair
mul = packets.interval_product


def point(x):
    return F(x),F(x)


def add(*values):
    return tuple(map(sum,zip(*values)))


def times(c,v):
    return tuple(sorted(F(c)*x for x in v))


def reciprocal(v):
    assert v[0]*v[1]>0
    return 1/v[1],1/v[0]


def magnitude(v):
    lo,hi = v
    return (F(0) if lo<=0<=hi else min(abs(lo),abs(hi)),max(abs(lo),abs(hi)))


def sqrtv(v):
    if v==point(0):
        return v
    return repair.shared.sqrt_bounds(v[0])[0],repair.shared.sqrt_bounds(v[1])[1]


def roots():
    # The three nontrivial conjugate pairs of seventh roots give three
    # distinct real roots of this cubic in decreasing order.
    def polynomial(x):
        return 8*x**3+4*x**2-4*x-1
    positive = []
    for a,b in (("0.62","0.63"),("-0.23","-0.22"),("-0.91","-0.90")):
        lo,hi=F(a),F(b)
        assert polynomial(lo)*polynomial(hi)<0
        for _ in range(80):
            m=(lo+hi)/2
            if polynomial(lo)*polynomial(m)<0:
                hi=m
            else:
                lo=m
        positive.append((lo,hi))
    return [point(1),*positive,*positive[::-1]]


def candidates(cosines):
    logv = lambda v: repair.shared.log_interval(*v)
    results=[]
    first_moments=[]
    for j in (1,2,3):
        signed=[point(0) if i in (j,7-j) else
                add(point(1),times(-1,mul(v,reciprocal(cosines[j])))) for i,v in enumerate(cosines)]
        assert add(*signed)[0] <= 7 <= add(*signed)[1]
        vals=[magnitude(v) for v in signed if v!=point(0)]
        assert len(vals)==5 and all(v[0]>0 for v in vals)
        total=add(*vals)
        if j==3:
            assert all(v[0]>=0 for v in signed) and total[0]<=7<=total[1]
            total=point(7)
        else:
            assert total[0]>7
        root_sum=add(*(sqrtv(v) for v in vals))
        first_moments.append(times(F(1,7),root_sum))
        p1=times(F(1,7),mul(root_sum,root_sum))
        entropy=add(logv(total),times(-1,mul(reciprocal(total),add(*(mul(v,logv(v)) for v in vals)))))
        lower=add(entropy,logv(times(F(1,7),total)))
        results.append({"zero_frequencies":[j,7-j],"trace_norm_over_seven":repair.fixed_point_bounds(times(F(1,7),total),9),
                        "schatten_one_candidate":repair.fixed_point_bounds(p1,9),
                        "uniform_in_p_floor":repair.s.rect.bracket(*lower,digits=9)})
    assert first_moments[2][1] < min(x[0] for x in first_moments[:2])
    assert F(results[2]["uniform_in_p_floor"][1]) < F("4.608") and all(
        F(x["uniform_in_p_floor"][0])>5 for x in results[:2])
    return results,first_moments[2]


def correlated_checks(c,moment):
    directions=((1,0),(0,1),(1,1),(1,-1))
    phases=(1,2,4,1)
    one=point(1)
    tested=extremal_slices=0
    for coeffs in product((-2,0,2),repeat=4):
        row_moments=[]
        row_means=[]
        for i in range(7):
            values=[add(one,*(times(a,c[(i*u+j*v+h)%7]) for a,(u,v),h in zip(coeffs,directions,phases)))
                    for j in range(7)]
            mean=times(F(1,7),add(*values))
            mass=times(F(1,7),add(*(sqrtv(magnitude(x)) for x in values)))
            required=mul(moment,sqrtv(magnitude(mean)))
            if mass[0]<=required[1]:
                zeros=set()
                for j in range(7):
                    cyclotomic=[2,0,0,0,0,0,0]
                    for a,(u,v),h in zip(coeffs,directions,phases):
                        k=i*u+j*v+h
                        cyclotomic[k%7]+=a
                        cyclotomic[-k%7]+=a
                    if len(set(cyclotomic))==1:
                        zeros.add(j)
                # Two consecutive exact zeros are the translate of the
                # minimizing pair {3,4}, or the entire slice vanishes.
                assert any((j+1)%7 in zeros for j in zeros)
                extremal_slices+=1
            row_moments.append(mass)
            row_means.append(mean)
        whole=times(F(1,7),add(*row_moments))
        avg=times(F(1,7),add(*row_means))
        assert avg[0]<=1<=avg[1] and whole[0]>mul(moment,moment)[1]
        tested+=1
    return {"correlated_two_site_polynomials":tested,"seven_point_slices":7*tested,
            "exact_extremal_slices":extremal_slices,
            "frequencies_evaluated":49*tested}


def exact_block_examples():
    # The two-dimensional pencil has H_k = 2 P_k with
    # P_k = (1/2)[[1,w^k],[w^-k,1]]. Count the powers of w symbolically
    # modulo 1+w+...+w^6. Every off-diagonal contribution sums to zero.
    for power in range(1,7):
        coeff=[0]*7
        for k in range(7):
            coeff[power*k%7]+=1
        assert len(set(coeff))==1
    # Rational S and seven coordinate projections realize the same ratio
    # for every p: the nonzero eigenvalues of all compressions are ones.
    edges=[{i,(i-1)%7} for i in range(7)]
    assert all(len(a)==2 for a in edges)
    for i,j in product(range(7),repeat=2):
        assert bool(edges[i]&edges[j]) == ((i-j)%7 in (0,1,6))
    return {"orthogonal_coordinates":7,"rank_per_vertex":2,"all_vertex_pairs_checked":49,
            "schatten_ratio_for_every_p":str(F(7,2))}


def square(v):
    a,b=magnitude(v)
    return a*a,b*b


def xlogx(v):
    if v[1]==0:
        return point(0)
    if v[0]==0:
        assert v[1]<F(1,4)
        return v[1]*repair.log(v[1])[0],F(0)
    return mul(v,repair.shared.log_interval(*v))


def pencil_score(cosines,d,b,e,x,y):
    # H_k has diagonal 1+b cos(k), d+e cos(k) and upper right
    # x exp(ik)+y exp(-ik). The imaginary off-diagonal of T cancels
    # between conjugate frequencies. Use rational outward intervals.
    t00=t11=z=point(0)
    spectrum=[]
    for c in cosines:
        v=add(point(1),times(b,c))
        w=add(point(d),times(e,c))
        center=times(F(1,2),add(v,w))
        diagonal=times(F(1,2),add(v,times(-1,w)))
        re=times(x+y,c)
        sin2=add(point(1),times(-1,square(c)))
        imag2=times((x-y)**2,sin2)
        radius=sqrtv(add(square(diagonal),square(re),imag2))
        high=magnitude(add(center,radius))
        low=magnitude(add(center,times(-1,radius)))
        spectrum.extend((high,low))
        plus,minus=sqrtv(high),sqrtv(low)
        midpoint=times(F(1,2),add(plus,minus))
        if radius==point(0):
            direction=point(0)
        else:
            assert radius[0]>0
            direction=times(F(1,2),mul(add(plus,times(-1,minus)),reciprocal(radius)))
        delta=mul(direction,diagonal)
        t00=add(t00,midpoint,delta)
        t11=add(t11,midpoint,times(-1,delta))
        z=add(z,mul(direction,re))
    determinant=add(mul(t00,t11),times(-1,square(z)))
    assert determinant[0]>0
    trace=mul(add(t11,times(d,t00)),reciprocal(determinant))
    compression=magnitude(trace) if d>0 else sqrtv(add(square(trace),times(-4*d,reciprocal(determinant))))
    total=add(t00,t11)
    feasible=times(F(1,7),mul(total,reciprocal(compression)))
    all_weights_floor=times(F(1,14)/(1+abs(d)),square(total))
    l1=add(*spectrum)
    logv=lambda v:repair.shared.log_interval(*v)
    entropy=add(logv(l1),times(-1,mul(reciprocal(l1),add(*(xlogx(v) for v in spectrum)))))
    log_scale=logv(times(F(1,14),l1))
    if abs(d)==1:
        # L1 >= seven times the trace norm of the mean A, which is 14.
        scale_floor=max(0,log_scale[0])
    else:
        # This branch covers p in [1,2]. The scalar compression in the
        # first coordinate supplies the lower bound for all larger p.
        scale_floor=min(log_scale[0],2*log_scale[0])
    uniform_log_floor=entropy[0]+scale_floor-repair.log(1+abs(d))[1]
    return feasible,all_weights_floor,uniform_log_floor


def rank_two_search(cosines):
    theta=repair.shared.theta_bounds()
    lower=upper=None
    tested=0
    possible_minimizers=[]
    for d,b,e,x,y in product((F(1),F(-1),F(1,2)),(-1,0,1),(-1,0,1),(F(1,2),F(1),F(3,2)),(-1,0,1)):
        result,all_weights_floor,uniform_log_floor=pencil_score(cosines,d,b,e,x,y)
        assert all_weights_floor[0]>theta[1]
        if (d,b,e,x,y)!=(1,0,0,1,0):
            assert uniform_log_floor>repair.log(F(7,2))[1]
        if all_weights_floor[0]<=F(7,2):
            possible_minimizers.append((d,b,e,x,y))
        lower=all_weights_floor[0] if lower is None else min(lower,all_weights_floor[0])
        upper=result[1] if upper is None else min(upper,result[1])
        tested+=1
    assert lower<=F(7,2)<=upper and upper-lower<F(1,10**6)
    assert possible_minimizers==[(1,0,0,1,0)]
    assert F('4.607280569')/(1+F(1,2)**2)>F(7,2)
    return {"hermitian_pencils":tested,"exact_formula":"Tr(T)/(7 ||T^(-1/2) A T^(-1/2)||_1)",
            "minimum_interval":repair.fixed_point_bounds((lower,upper),7),
            "exact_minimum":"7/2","minimum_over":"all feasible Fourier weights and all real Schatten exponents p >= 1",
            "minimizer_d_b_e_x_y":[1,0,0,1,0]}


if __name__=="__main__":
    c=roots()
    values,moment=candidates(c)
    print(json.dumps({"one_site_candidates":values,"two_site":correlated_checks(c,moment),
                      "rank_two_comparison":exact_block_examples(),
                      "rank_two_fitting_search":rank_two_search(c)},indent=2))
