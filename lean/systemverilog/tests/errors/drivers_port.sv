// 6.5: a variable connected to an output port is driven by the port
module drv(output logic y);
  assign y = 1;
endmodule
module top;
  logic x, y;
  drv d1(.y(x));
  drv d2(.y(y));
  initial x = 0;
endmodule
