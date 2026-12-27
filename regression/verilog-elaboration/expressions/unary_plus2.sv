module main;

  // 1800-2017 A.8.3: a select or a range may start with a unary plus;
  // only [+] is a sequence operator.
  parameter P = 3;
  wire [+P:0] w = 'b1010;
  wire [7:0] x = 'b10;

  initial p0: assert ($bits(w) == 4);
  initial p1: assert (w[+1] == 1);
  initial p2: assert (w[+P -: 2] == 'b10);
  initial p3: assert (x[+1]);

endmodule
