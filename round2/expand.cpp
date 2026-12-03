#include <array>
#include <vector>
#include <fstream>
#include <iostream>
#include <numeric>
#include <cstdint>
#include <algorithm>
using namespace std;
constexpr uint32_t Q=100000000;
const array<uint32_t,9> ten{1,10,100,1000,10000,100000,1000000,10000000,Q};
vector<uint16_t> smallest(Q);
vector<bool> seen(Q);
vector<uint32_t> todo;
ofstream cert("round2/edges8.bin",ios::binary);
uint32_t image(uint32_t n){
    uint64_t v=0;
    while(n>1){
        uint32_t f=smallest[n]?smallest[n]:n;
        auto place=upper_bound(ten.begin(),ten.end(),f);
        v=v*(*place)+f;
        if(v>=Q)return Q;
        n/=f;
    }
    return v;
}
void visit(uint32_t x,uint32_t y,uint8_t cuts){
    if(seen[y])return;
    seen[y]=true;
    todo.push_back(y);
    cert.write((char*)&x,4);cert.write((char*)&y,4);cert.write((char*)&cuts,1);
}
void split(uint32_t x,const string &w,int i,uint32_t out,int used,uint8_t cuts){
    if(i==(int)w.size()){
        if(out>x)visit(x,out,cuts);
        return;
    }
    if(w[i]=='0')return;
    uint32_t n=0;
    for(int j=i;j<(int)w.size();++j){
        n=10*n+w[j]-'0';
        if(n<2)continue;
        uint32_t v=image(n);
        if(v>=Q)continue;
        int len=upper_bound(ten.begin(),ten.end(),v)-ten.begin();
        if(used+len+w.size()-j-1>8)continue;
        split(x,w,j+1,out*ten[len]+v,used+len,cuts|(1u<<j));
    }
}
int main(){
    for(uint32_t p=2;p*p<Q;++p)if(!smallest[p])
        for(uint32_t v=p*p;v<Q;v+=p)if(!smallest[v])smallest[v]=p;
    for(uint32_t n=7;n<Q;n=n*10+7)visit(0,n,0);
    for(size_t i=0;i<todo.size();++i){
        uint32_t x=todo[i];
        split(x,to_string(x),0,0,0,0);
    }
    uint32_t count=0,first=0,g=0;
    for(auto y:todo)if(y>=10000000){
        if(first==0)first=y;
        g=gcd(g,max(first,y)-min(first,y));++count;
    }
    cout<<"8-digit words "<<count<<" gcd "<<g<<" total tree "<<todo.size()<<endl;
}
