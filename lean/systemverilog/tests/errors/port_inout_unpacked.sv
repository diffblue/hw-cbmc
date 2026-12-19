// 23.3.3: an inout port of an unpacked array type and its connection
module child(inout wire [7:0] w [2]);
endmodule
module top;
  wire [7:0] x [3];
  child c(.w(x));
endmodule
