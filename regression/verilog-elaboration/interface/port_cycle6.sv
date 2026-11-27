// As port_cycle2, for an array of interface ports that is bound to an
// array of interface instances.
interface I #(parameter W=8); logic [W-1:0] a; endinterface
module pw(I s[0:1]); wire [3:0] z; p0: assert final (s[1].W==8); p1: assert final (s[1].W==4); endmodule
module main;
  pw u(.s(arr));
  I #($bits(u.z)) arr[0:1]();
endmodule
