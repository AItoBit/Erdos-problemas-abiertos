// Lattice-restricted test for nine points. Compile with -O3 -std=c++17.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

struct Point { int x,y,q; };
int g; // metric in {0,1}
int norm(int x, int y) { return x*x + g*x*y + y*y; }
int area(Point a, Point b, Point c) {
    return (b.x-a.x)*(c.y-a.y)-(b.y-a.y)*(c.x-a.x);
}
constexpr int n=9, radius=7;
Point a[n];
int occurrences[3*radius*radius+1], distinct;
std::vector<Point> pool;
std::uint64_t nodes=0;

bool extend(int k, int start) {
    ++nodes;
    if (k==n) {
        int mask=0;
        for (int c : occurrences) if (c) mask |= 1<<c;
        if (mask!=(1<<n)-2) return false;
        for (auto p : a) std::cout << "(" << p.x << "," << p.y << ") ";
        return true;
    }
    for (int id=start; id+n-k<=int(pool.size()); ++id) {
        Point p=pool[id];
        // Exchange endpoints by central inversion if all points are negative.
        if (k==2 && area(a[0],a[1],p)<0) continue;
        a[k]=p;
        int ds[n], size=0;
        bool valid=true;
        for (int i=0;i<k && valid;++i) {
            int d=norm(a[i].x-p.x,a[i].y-p.y);
            if (d>a[1].q) { valid=false; break; }
            if (occurrences[d]++==0) ++distinct;
            ds[size++]=d;
            if (distinct>=n || occurrences[d]>=n) { valid=false; break; }
            for (int j=0;j<i && valid;++j) {
                if (area(a[j],a[i],p)==0) { valid=false; break; }
                for (int h=0;h<j;++h) {
                    if ((p.q-a[h].q)*area(a[h],a[j],a[i])
                       -(a[i].q-a[h].q)*area(a[h],a[j],p)
                       +(a[j].q-a[h].q)*area(a[h],a[i],p)==0) {
                        valid=false;
                        break;
                    }
                }
            }
        }
        if (valid && extend(k+1,id+1)) return true;
        for (int i=0;i<size;++i) if (--occurrences[ds[i]]==0) --distinct;
    }
    return false;
}

int main() {
    a[0]={0,0,0};
    for (g=0;g<=1;++g) {
        nodes=0;
        int pairs=0;
        for (int x=1;x<=radius;++x) for (int y=0;y<=x;++y) {
            ++pairs;
            a[1]={x,y,norm(x,y)};
            distinct=1;
            occurrences[a[1].q]=1;
            pool.clear();
            for (int u=-2*x;u<=2*x;++u) for (int v=-2*x;v<=2*x;++v) {
                Point p={u,v,norm(u,v)};
                if (area(a[0],a[1],p) && p.q<=a[1].q && norm(u-x,v-y)<=a[1].q)
                    pool.push_back(p);
            }
            std::partition(pool.begin(),pool.end(),[](Point p){return area(a[0],a[1],p)>0;});
            if (extend(2,0)) return 1;
            assert(distinct==1 && occurrences[a[1].q]==1);
            occurrences[a[1].q]=0;
        }
        std::cout<<"g "<<g<<" diameter vectors "<<pairs<<" solutions 0\n";
    }
}
