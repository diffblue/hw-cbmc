module main(input [63:0] a, output [6:0] y);

  // The recursion ends when n, which is a constant, is zero.
  function automatic [6:0] ones(input [63:0] v, input int n);
    if(n == 0)
      ones = 0;
    else
      ones = ones(v, n - 1) + v[n - 1];
  endfunction

  assign y = ones(a, 32);

  p0: assert final (y <= 32);
  p1: assert final (a[31:0] == '1 -> y == 32);

endmodule
