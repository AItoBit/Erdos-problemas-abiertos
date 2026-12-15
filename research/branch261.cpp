// Verify interior splits for x=1 by two independent state encodings.
#include <cstdint>
#include <iostream>
using U = std::uint64_t;
int main() {
    U r=1,d=0, splits=0;
    for (U j=1;j<=5200000000ULL;++j) {
        const bool fork=(2*r==j+1);
        if (fork!=(d==0)) return 1;
        r*=2;
        if (r>j) r-=j;
        d=(2*d>=j ? 2*d-j : j-2*d);
        if (r<1 || r>j || d!=(2*r>j+2 ? 2*r-(j+2) : j+2-2*r)) return 2;
        if (fork) {
            ++splits;
            std::cout<<"two interior choices at "<<j<<"\n";
        }
    }
    std::cout<<"splits "<<splits<<" paths "<<(U(1)<<splits)<<"\n";
}
