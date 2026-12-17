// Interconnect nets are not simulated (6.6.8)
module top;
  interconnect bus;
  mod_i m1(bus);
  mod_o m2(bus);
endmodule
module mod_i(input in);
  initial #1 $display("%b", in);
endmodule
module mod_o(output out);
  assign out = 1'b1;
endmodule
