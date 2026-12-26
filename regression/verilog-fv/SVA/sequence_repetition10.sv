module main(input clk);

  // count up
  int x = 0;

  always_ff @(posedge clk)
    x++;

  // 1800-2017 16.9.2: [+] is equivalent to [*1:$].

  // passes, with a match that ends when x is 5
  p0: assert property (x == 0 |-> 1[+] ##0 x == 5);
  p1: assert property (x == 0 |-> (x < 5)[+] ##1 x == 5);

  // fails when x is 3
  p2: assert property (x == 0 |-> (x < 3)[+] ##1 x == 5);

endmodule
