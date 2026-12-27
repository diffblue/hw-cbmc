// A counter with an asynchronous reset and an enable, in a submodule.
module counter(input clk, input rst_n, input en, output reg [3:0] q);
  initial q = 0;
  always_ff @(posedge clk or negedge rst_n)
    if(!rst_n)
      q <= 0;
    else if(en)
      q <= q == 9 ? 4'd0 : q + 4'd1;
endmodule

module main(input clk, input rst_n, input en);
  wire [3:0] q;
  counter u1(.clk, .rst_n, .en, .q);
endmodule
