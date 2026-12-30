// The parameter value of an array of interface instances refers to u,
// whose interface port is bound to an element of the array. The
// parameters of the element are the defaults.
interface I #(parameter W=8); logic [W-1:0] a; endinterface
module pw(I s); wire [7:0] z; p0: assert final (s.a==1); p1: assert final (s.a==2); endmodule
module main;
  pw u(.s(arr[1]));
  I #($bits(u.z)) arr[0:1](); assign arr[1].a = 1;
endmodule
