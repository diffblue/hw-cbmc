// Valid designs that are close to errors that are reported.
module ansi #(parameter type T, parameter N = 1)();
  T x;
endmodule

module body();
  parameter type T;
  T x;
endmodule

module main(input logic clk, a);

  // parameters that depend on each other without a cycle
  parameter P = 1;
  parameter Q = P + 1;
  parameter R = P + Q;

  p0: assert final (R == 3);

  // type parameters without a default that are given a type
  ansi #(int) i1();
  ansi #(.N(2), .T(logic [3:0])) i2();
  ansi #(byte, 3) i3();
  body #(.T(bit)) i4();

  p1: assert final ($bits(i2.x) == 4 && $bits(i3.x) == 8 && $bits(i4.x) == 1);

  // nested instances of a sequence
  sequence s;
    a ##1 a
  endsequence

  sequence t;
    s ##1 a
  endsequence

  p2: assert property (@(posedge clk) t |-> a);

  // return without a value
  function void f();
    return;
  endfunction

  task k();
    return;
  endtask

endmodule
