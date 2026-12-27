// 1800-2017 16.9.2: the number of repetitions and the bounds of the
// range are constant expressions.

module sub #(parameter P = 1)(input clk, input int x);

  // the last match ends when x is P
  p0: assert property (x == 0 |-> 1[*P+1] ##0 x == P);
  p1: assert property (x == 0 |-> 1[*P:P+1] ##0 x == P);
  p2: assert property (x == 0 |-> (x != 0)[->P:2*P-1] ##0 x == P);

  // fails, there is no match that ends when x is P+1
  p3: assert property (x == 0 |-> 1[*P+1] ##0 x == P+1);
  p4: assert property (x == 0 |-> 1[*P:P+1] ##0 x == P+1);

endmodule

module main(input clk);

  // count up
  int x = 0;

  always_ff @(posedge clk)
    x++;

  // the default and an overridden value
  sub s1(clk, x);
  sub #(.P(3)) s3(clk, x);

  // genvar
  for(genvar i = 0; i < 3; i++) begin : g
    p0: assert property (x == 0 |-> 1[*i+1] ##0 x == i);
    p1: assert property (x == 0 |-> 1[*0:i] ##1 x == i);
    p2: assert property (x == 0 |-> 1[*i+1] ##0 x == i+1);
  end

  // constant function
  function automatic int plus_one(int value);
    plus_one = value + 1;
  endfunction

  p0: assert property (x == 0 |-> 1[*plus_one(2)] ##0 x == 2);
  p1: assert property (x == 0 |-> 1[*plus_one(2):4] ##0 x == 1);

  // system function
  p2: assert property (x == 0 |-> 1[*$clog2(8)] ##0 x == 2);
  p3: assert property (x == 0 |-> 1[*$clog2(8):4] ##0 x == 1);

  // $ may be the value of a parameter (6.20.7)
  localparam UNBOUNDED = $;
  p4: assert property (x == 0 |-> 1[*1:UNBOUNDED] ##0 x == 4);
  p5: assert property (x == 0 |-> (x < 3)[*1:UNBOUNDED] ##0 x == 4);

endmodule
