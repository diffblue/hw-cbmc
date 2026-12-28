// an inout port is not a variable, also in SystemVerilog (23.3.3)
module main(x);
  inout x;
  reg x;
endmodule
