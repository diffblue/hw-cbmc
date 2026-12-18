// 23.3.3, 6.22.3, 7.6: an output port of an unpacked array type and its
// connection have the same number of elements
module child(output logic [21:0] o [0:1]);
endmodule
module top;
  logic [21:0] x [0:2];
  child c(.o(x));
endmodule
