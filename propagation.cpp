// Check m(4I) - m(I) <= 3 u(I) + n(I)/D + O(1) from a centered H-letter word.
// Example: c++ -O3 -std=c++17 propagation.cpp -o propagation && ./propagation 13 7
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

struct Transition { int from, to, credit; };

int main(int argc, char **argv) {
    const int H = argc>1 ? std::atoi(argv[1]) : 13;
    const int denominator = argc>2 ? std::atoi(argv[2]) : 7;
    if (H<3 || H%2==0 || H>15 || denominator<1) return 2;
    const int h = H/2;
    int tail_count = 1;
    for (int j=0; j<H-1; ++j) tail_count *= 3;
    std::array<int, 15> word{}, chosen{}, forced{};
    std::vector<Transition> edges;
    for (int parity=0; parity<2; ++parity) {
        auto visit = [&](auto&& self,int length,int code)->void {
            if (length<H) {
                for (int letter=0; letter<3; ++letter) {
                    if (letter==2 && length>=1 && word[length-1]==2) continue;
                    if (letter==2 && length>=2 && word[length-2]==2 &&
                        (parity+length-2-h)%2==0) continue;
                    word[length]=letter;
                    self(self,length+1,3*code+letter);
                }
                return;
            }
            int ns=0, nf=0;
            for (int j=0;j<H;++j) {
                if (word[j]==1) chosen[ns++]=j-h;
                if (word[j]==2) forced[nf++]=j-h;
            }
            if (nf>=2) {
                // Consecutive forced sums have differences g_j + g_(j+1)
                // where all summand gaps g_j are positive.
                const int first_diff=forced[1]-forced[0];
                bool possible=false;
                for (int d=1;d<first_diff && !possible;++d) {
                    if ((parity+forced[0]-d)%2!=0) continue;
                    int gap=d;
                    bool good=true;
                    for (int k=1;k<nf;++k) {
                        gap=forced[k]-forced[k-1]-gap;
                        if (gap<1) {good=false; break;}
                    }
                    possible=good;
                }
                if (!possible) return;
            }
            bool can0=true, can2=true;
            auto exclude_near = [&](int z) {
                if (-1<=z && z<=1) can0=false;
                if (0<=z && z<=2) can2=false;
            };
            auto exclude_at = [&](int z) {
                if (z==0) can0=false;
                if (z==2) can2=false;
            };
            for (int k=1;k<ns;++k) exclude_near(chosen[k-1]+chosen[k]);
            for (int k=2;k<nf;++k) exclude_near(forced[k-2]+forced[k]);
            for (int k=3;k<ns;++k)
                exclude_at(chosen[k-3]+chosen[k-2]+chosen[k-1]+chosen[k]);
            for (int k=6;k<nf;++k)
                exclude_at(forced[k-6]+forced[k-4]+forced[k-2]+forced[k]);
            const int is_center=word[h-1]==2 && word[h]==1 && word[h+1]==2;
            const int unforced=word[h]==0;
            const int credit=denominator*(can0+can2-is_center-3*unforced)-1;
            const int prior=parity*tail_count+code/3;
            const int next=(1-parity)*tail_count+code%tail_count;
            edges.push_back({prior,next,credit});
        };
        visit(visit,0,0);
    }
    const int vertices=2*tail_count;
    std::vector<int> potential(vertices,0);
    for (int sweep=1;sweep<=100;++sweep) {
        bool changed=false;
        for (auto e:edges) {
            const int next=potential[e.from]+e.credit;
            if (next>potential[e.to]) {potential[e.to]=next;changed=true;}
        }
        if (!changed) {
            for (auto e:edges)
                if (e.credit > potential[e.to]-potential[e.from])
                    throw std::runtime_error("invalid potential");
            int hi=*std::max_element(potential.begin(),potential.end());
            std::cout<<"certified H="<<H<<" D="<<denominator<<" edges="<<edges.size()
                     <<" integral potential range=0.."<<hi<<" sweeps="<<sweep<<"\n";
            return 0;
        }
    }
    std::cout<<"no potential found H="<<H<<" D="<<denominator<<" edges="<<edges.size()<<"\n";
    return 1;
}
