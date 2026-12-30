module coverage(input clk, input [3:0] value);

  covergroup cg @(posedge clk);
    cp: coverpoint value {
      bins max = {5};
      bins overflow = {[6:15]};
    }
  endgroup

  cg c = new;

endmodule

module counter(input clk, input enable);

  // saturates at LIMIT
  parameter LIMIT = 5;
  reg [3:0] value = 0;

  always_ff @(posedge clk)
    if(enable && value != LIMIT)
      value <= value + 1;

endmodule

module main(input clk, input enable);

  counter #(5) u1(clk, enable);
  counter #(3) u2(clk, enable);

  // The coverage model is separate from the design. There is a covergroup
  // for each instance of the design.
  bind counter coverage cov(.clk(clk), .value(value));

endmodule
