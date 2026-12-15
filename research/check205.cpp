// Fixed integer thresholds. The rational checks for these cutoffs are in thresholds.py.
#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;

int main() {
    constexpr int N=100000000;
    vector<uint8_t> omega(N+1);
    vector<bool> squarefree(N+1,true);
    for (int p=2;p<=N;p++) if (!omega[p]) {
        for (int64_t q=p;q<=N;q*=p)
            for (int i=q;i<=N;i+=q) {
                ++omega[i];
                if (q>p) squarefree[i]=false;
            }
    }
    int prev=0, record=0, count=0, largest=0, sf=0;
    for (int n=1;n<=N;++n) {
        if (squarefree[n]) {
            if (prev && n-prev>record) {
                record=n-prev;
                cout<<"gap "<<record<<" from "<<prev<<" to "<<n<<'\n';
            }
            prev=n;
            ++sf;
        }
        if (n%2==0) continue;
        bool representable=false;
        for (int b=1;b<=n;b*=2) {
            const int m=n-b;
            // Real.log 0 = 0 in Lean. m=0,1,2 do not give a strict inequality.
            if (m>=3 && omega[m] < 1+(m>=16)+(m>=1619)) {
                representable=true;
                break;
            }
        }
        if (!representable) {
            ++count;
            largest=n;
        }
    }
    cout<<"N "<<N<<" squarefree "<<sf<<" final "<<prev<<'\n';
    cout<<"odd exceptions "<<count<<" largest "<<largest<<'\n';
    for(int b=1;b<=largest;b*=2) {
        int m=largest-b;
        cout<<b<<' '<<m<<' '<<int(omega[m])<<'\n';
    }
}
