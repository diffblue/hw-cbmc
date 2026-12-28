// Bind directives (1800-2017 23.11) with the Lean front end: the
// assertions of bound modules are carried over.  `observer` is bound into
// the instance c1 only, `limit` into every instance of `counter`.
module observer(input clk, input [7:0] cnt);
  p0: assert property (@(posedge clk) cnt != 8'd3);
endmodule

module limit #(parameter LIMIT = 1) (input clk, input [7:0] cnt);
  p0: assert property (@(posedge clk) cnt <= LIMIT);
endmodule

module counter(input clk);
  reg [7:0] cnt;
  initial cnt = 0;
  always @(posedge clk) cnt <= cnt + 1;
endmodule

module main(input clk);
  counter c1(clk);
  counter c2(clk);
endmodule

bind main.c1 observer obs(.clk(clk), .cnt(cnt));
bind counter limit #(.LIMIT(100)) lim(.clk(clk), .cnt(cnt));
