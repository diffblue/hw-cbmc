class P #(int a = 1);
  parameter int b = 2;
endclass
module top;
  int x;
  initial x = P::b;
endmodule
