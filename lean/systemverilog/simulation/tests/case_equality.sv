// The result of === and !== is 1'b0 or 1'b1 (11.4.5), but a 4-state value
// when an operand is 4-state (11.3.4): an x computed from it later is not
// coerced to 0.  Division by zero yields x also for 2-state operands
// (11.3.4, 11.4.3); the x is coerced to 0 only when stored in a 2-state
// variable.
module top;
  logic [3:0] a;
  int n, z, div2;
  integer div4;
  bit b;
  logic l;
  initial begin
    a = 4'd3; n = 8; z = 0;
    $display("%b", (a === a) / (a !== a));
    $display("%b", unsigned'((a[0] ? 1'bx : 1'bx) ? (a !== a) : (a === a)));
    $display("%b", (a === 4'bxx11) + 1'bx);
    l = (a === a) / (a !== a);
    b = (a === a) / (a !== a);
    $display("%b %b", l, b);
    // 11.3.4: div2 gets 'x coerced to int, or 0; div4 gets 'x
    div2 = n / z + n;
    div4 = n / z + n;
    $display("%0d %0d", div2, div4);
    $display("%b", n / z);
    $display("%b", n % z);
    $display("%0d", int'(n / z));
    $display("%b", (n / z) == 1);
    // 2-state operands: the result of === is 2-state
    $display("%b", (n === z) + 1'b1);
  end
endmodule
