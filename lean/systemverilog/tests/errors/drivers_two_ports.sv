// 6.5: a variable connected to two output ports
module drv(input logic a, output logic y);
  assign y = a;
endmodule
module top(input logic a);
  logic x;
  drv i_a(.a(a), .y(x));
  drv i_b(.a(~a), .y(x));
endmodule
