// always_latch, which the Verilog front end does not support
module main(input clk, input en, input [3:0] d);
  logic [3:0] q;
  always_latch
    if(en)
      q <= d;
endmodule
