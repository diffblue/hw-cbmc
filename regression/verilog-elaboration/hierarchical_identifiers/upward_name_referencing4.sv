module producer(input clk);
  reg [3:0] cnt = 0;
  always @(posedge clk) cnt <= cnt + 1;
endmodule

module consumer(input clk);
  wire [3:0] probe;

  // Upward name referencing (1800-2017 23.8) into a sibling instance
  // that is instantiated after this one.
  assign probe = top.prod.cnt;

  p_ok: assert property (@(posedge clk) probe == top.prod.cnt);
endmodule

module top(input clk);
  // The consumer comes first: when it is elaborated, the contents of
  // the sibling producer instance do not exist yet.
  consumer cons(.clk(clk));
  producer prod(.clk(clk));
endmodule
