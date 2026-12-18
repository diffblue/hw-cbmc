// 23.3.3, 6.22.3, 7.6: the element types of an unpacked output port and
// of its connection are equivalent
module child(output int o [0:2]);
endmodule
module top;
  byte y [5:7];
  child c(y);
endmodule
