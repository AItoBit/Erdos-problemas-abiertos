// Sweep the 3-smooth thresholds, recomputing only columns at or right of a new cell.
// A chosen pair of consecutive bits in one column forbids the lower bit in the next.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;

int main() {
    using U = uint64_t;
    constexpr int depth = 26;
    U limit = 1;
    for (int j=0; j<depth; ++j) limit *= 3;
    map<U, int> events;
    for (U a=1,i=0; a<limit; a*=2, ++i)
        for (U m=a; m<limit; m*=3) events.emplace(m, i);
    int h[64] = {}, last=-1, prev=0, size=0;
    vector<int> table[64];
    for (auto [m,x] : events) {
        ++h[x];
        ++size;
        last = max(x,last);
        for (int i=x; i<=last; ++i) {
            assert(h[i] > 0 && h[i] <= depth);
            const int len=1<<(h[i]-1);
            auto &out=table[i];
            out.assign(len,-1);
            for (int s=0; s<2*len; ++s) {
                int weight=__builtin_popcount(static_cast<unsigned>(s));
                if (i) {
                    const int mask=static_cast<int>(table[i-1].size())-1;
                    weight+=table[i-1][mask & ~s];
                }
                const int blocked=s & (s>>1);
                out[blocked]=max(out[blocked],weight);
            }
            // Make out[S] the best weight whose blocked bits are a subset of S.
            for (int step=1;step<len;step*=2)
                for (int b=0;b<len;b+=step*2)
                    for (int j=0;j<step;++j)
                        out[b+step+j]=max(out[b+step+j],out[b+j]);
        }
        int best=table[last].back();
        assert(prev <= best && best <= prev+1);
        cout<<m<<' '<<size<<' '<<best<<' '<<size-best<<' '<<best-prev<<'\n';
        prev=best;
    }
}
