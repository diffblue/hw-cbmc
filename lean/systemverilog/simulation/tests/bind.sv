// Bind directives with a target scope (23.11): an assertion module is
// bound into every instance of `counter`.  The bound instances are part
// of the hierarchy (`%m`), their processes run, and their concurrent and
// immediate assertions are checked.  The parameter value `MAX - 1` and the
// actual `cnt` are resolved in the target scope.
//   c1 (MAX = 4): cnt is 1, 2, 3, 4, 0, 1, 2 after the ticks 5, 15, ..., 65
//   c2 (MAX = 2): cnt is 1, 2, 0, 1, 2, 0, 1
module range_chk #(parameter int LIMIT = 3) (input logic clk, input logic [7:0] cnt);
  initial #1 $display("%m: LIMIT=%0d", LIMIT);
  // fails when the counter of the instance reaches its MAX
  a_limit: assert property (@(posedge clk) cnt <= LIMIT)
    else $display("%m.a_limit: cnt=%0d exceeds %0d at %0t", $sampled(cnt), LIMIT, $time);
  // never fails
  a_bound: assert property (@(posedge clk) cnt <= LIMIT + 1);
  // holds: the counter wraps after MAX
  a_wrap: assert property (@(posedge clk) cnt == LIMIT + 1 |=> cnt == 0);
  always @(posedge clk)
    if (cnt == 2) $display("%m: cnt is 2 at %0t", $time);
endmodule

module four_chk (input logic clk, input logic [7:0] cnt);
  // an immediate assertion in a bound module: fails in c1 at 40
  always @(negedge clk)
    a_four: assert (cnt != 4);
endmodule

module counter #(parameter int MAX = 5) (input logic clk);
  logic [7:0] cnt = 0;
  always @(posedge clk) cnt <= cnt == MAX ? 8'd0 : cnt + 8'd1;
endmodule

module tb;
  logic clk = 0;
  always #5 clk = ~clk;
  counter #(.MAX(4)) c1 (clk);
  counter #(.MAX(2)) c2 (clk);
  // a directive in a module, with ordered connections
  bind counter four_chk f_chk (clk, cnt);
  initial begin
    // a hierarchical reference into a bound instance
    #2 $display("c1.r_chk.LIMIT=%0d c2.r_chk.LIMIT=%0d", c1.r_chk.LIMIT, c2.r_chk.LIMIT);
    #68 $finish;
  end
endmodule

// a directive of the compilation unit, with named connections
bind counter range_chk #(.LIMIT(MAX - 1)) r_chk (.clk(clk), .cnt(cnt));
