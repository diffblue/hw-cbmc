module main(input clk, input [3:0] a, b, input signed [3:0] s, input c);

  typedef struct packed {logic [2:0] h; logic [4:0] l;} S;
  typedef union packed {logic [7:0] w; S s;} U;

  // The assignment context (1800-2017 10.8, 11.6.1) of packed structs and
  // unions, in various kinds of assignments.
  U u1, u2;
  assign u1 = a + b;
  p0: assert final (u1 == 8'(a) + 8'(b));
  assign u2 = s;
  p1: assert final (u2 == {{4{s[3]}}, s});

  // procedural assignments
  S s1, s2;
  always_comb s1 = a * b;
  p2: assert final (s1 == 8'(a) * 8'(b));

  initial s2 = 0;
  always_ff @(posedge clk) s2 <= s;
  p3: assert property (@(posedge clk) 1 |=> s2 == $past({{4{s[3]}}, s}));

  // function arguments
  function automatic [7:0] f(input S x);
    return x;
  endfunction

  p4: assert final (f(a + b) == 8'(a) + 8'(b));

  // the expression is unsigned if one of the operands is
  S s3;
  assign s3 = c ? s : a;
  p5: assert final (s3 == {4'b0000, c ? s : a});

  // the operands of == are not context-determined
  S s4;
  assign s4 = a == b;
  p6: assert final (s4 == (a == b));

  // x is retained
  S s5;
  assign s5 = 4'bxx10;
  p7: assert final (s5[7:4] === 0 && s5[1:0] === 2'b10);

  p8: assert final (u1 != 16);

endmodule
