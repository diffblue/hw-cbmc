module producer(input clk);
  reg [3:0] cnt = 0;
  always @(posedge clk) cnt <= cnt + 1;
endmodule

module consumer(input clk);
  wire [3:0] probe;
  assign probe = top.prod.cnt;

  // Upward name referencing (1800-2017 23.8) in the body of named
  // property and sequence declarations.
  property p_ok_prop;
    probe == top.prod.cnt;
  endproperty

  sequence s_bad;
    top.prod.cnt == 0;
  endsequence

  property p_root_prop;
    probe == $root.top.prod.cnt;
  endproperty

  p_ok: assert property (@(posedge clk) p_ok_prop);
  p_bad: assert property (@(posedge clk) s_bad);
  p_root: assert property (@(posedge clk) p_root_prop);
endmodule

module top(input clk);
  producer prod(.clk(clk));
  consumer cons(.clk(clk));
endmodule
