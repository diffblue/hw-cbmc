// An array of interface instances connected to the interface port of an
// array of instances: the elements would be bound pairwise (23.3.3.5),
// which svsim and svsynth do not support.
interface pif;
  logic [7:0] a;
endinterface

module sub(pif s, output [7:0] o);
  assign o = s.a;
endmodule

module top;
  pif arr[0:1]();
  wire [7:0] o0, o1;
  sub s[1:0](.s(arr), .o({o1, o0}));
endmodule
