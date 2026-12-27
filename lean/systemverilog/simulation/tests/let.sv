// let declarations are expanded at their uses (11.12)
package lp;
  localparam int K = 10;
  let addk(v) = v + K;
endpackage

let unit_or(a, b) = a | b;

module top;
  import lp::*;
  logic [3:0] a = 12, b = 15, c = 7;
  logic d;
  bit [3:0] nib;
  logic [7:0] m;
  logic [3:0] xz = 4'b10xz;
  let op(x, y, z) = |((x | y) & z);
  let eq(x, y = b) = x == y;
  let tmp = a && b;
  let mult(x, y) = ($bits(x) + $bits(y))'(x * y);
  // a typed formal: the actual is cast to bit [3:0] (11.12)
  let ones(bit [3:0] v) = v;
  let twice(n) = 2 * n;
  localparam int P = twice(21);
  function automatic int f(int v);
    let sq(k) = k * k;
    return sq(v) + 1;
  endfunction
  initial begin
    d = op(.x(a), .y(b), .z(c));
    $display("op=%b eq=%b eq2=%b tmp=%b", d, eq(a, 12), eq(b), tmp);
    m = mult(a, b);
    $display("mult=%0d width=%0d", m, $bits(mult(a, b)));
    nib = ones(xz);
    $display("ones=%b P=%0d f=%0d", nib, P, f(5));
    $display("addk=%0d unit_or=%b", addk(a), unit_or(a, 4'b0001));
    begin
      let inc(v) = v + 1;
      $display("inc=%0d", inc(c));
    end
  end
endmodule
