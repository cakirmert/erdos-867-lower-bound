"""Independent exact replay for the word inequality, using only Python's standard library.

The default H=13, D=7 verifies the bound with additive interval error 41/7.
"""
from array import array
from itertools import product
from sys import argv


def can_be_consecutive_sums(sums):
    if len(sums) <= 1:
        return True
    z, z_next = sums[:2]
    # The first gap is positive and less than z_next-z.
    for left in range((2*z-z_next+2)//2, (z-1)//2+1):
        previous = left
        for pair_sum in sums:
            current = pair_sum-previous
            if current <= previous:
                break
            previous = current
        else:
            return True
    return False


def make_graph(H,D):
    h = H//2
    tail = 3**(H-1)
    starts, ends, weights = array("I"), array("I"), array("b")
    for parity in (0,1):
        site = 1000+parity
        for number, word in enumerate(product((0,1,2),repeat=H)):
            sums = [site+j-h for j,x in enumerate(word) if x==2]
            if not can_be_consecutive_sums(sums):
                continue
            chosen = [site+j-h for j,x in enumerate(word) if x==1]
            middle_holes = ({x+y for x,y in zip(chosen,chosen[1:])} |
                            {x+y for x,y in zip(sums,sums[2:])})
            higher_holes = ({sum(chosen[j:j+4]) for j in range(len(chosen)-3)} |
                            {sum(sums[j:j+7:2]) for j in range(len(sums)-6)})
            possible = sum(not ({v-1,v,v+1}&middle_holes) and 2*v not in higher_holes
                           for v in (2*site,2*site+1))
            center = word[h-1:h+2]==(2,1,2)
            unforced = word[h]==0
            starts.append(parity*tail+number//3)
            ends.append((1-parity)*tail+number%tail)
            weights.append(D*(possible-center-3*unforced)-1)
    return 2*tail, starts, ends, weights


def verify(H=13,D=7):
    n, starts, ends, weights = make_graph(H,D)
    potential = [0]*n
    for sweep in range(1,101):
        altered = False
        for x,y,weight in zip(starts,ends,weights):
            candidate = potential[x]+weight
            if potential[y]<candidate:
                potential[y] = candidate
                altered = True
        if not altered:
            break
    else:
        raise ValueError("This parameter choice did not yield a verified potential")
    if any(potential[y]-potential[x]<w for x,y,w in zip(starts,ends,weights)):
        raise ValueError("Invalid edge")
    print("verified",H,D,"edges",len(weights),"potential",min(potential),max(potential),"sweeps",sweep)
    return max(potential)-min(potential)


if __name__=="__main__":
    verify(*map(int,argv[1:]))
