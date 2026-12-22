// The implicit sensitivity of always_comb (9.2.2.2.1) and @* (9.4.2.2):
// the signals read in for, while, repeat and foreach loops, case
// statements, variable selects of arrays and vectors and immediate
// assertions, except the variables the block writes itself; @* with nested
// if statements and conditional expressions.
module tb;
  logic [3:0] a, b, sel;
  logic [3:0] arr [4];
  logic [3:0] y1, y2, y3, y4, y5, y6;
  logic [1:0] idx;
  int n;
  // a loop, a case statement, a select with a variable index, foreach,
  // while and repeat loops, an assertion: always_comb is sensitive to
  // everything they read except what the block writes (9.2.2.2.1)
  always_comb begin
    y1 = 0;
    for (int i = 0; i < 4; i++) y1 = y1 + arr[i];
  end
  always_comb
    case (sel)
      4'd0: y2 = a;
      4'd1: y2 = b;
      default: y2 = a ^ b;
    endcase
  always_comb begin
    y3 = 0;
    y3[idx] = a[idx];
    foreach (arr[j]) if (arr[j] == b) y3[3] = 1'b1;
  end
  always_comb begin
    y4 = a;
    n = 0;
    while (y4 > b) begin y4 = y4 - 1; n++; end
    repeat (sel[1:0]) y4 = y4 + 1;
    assert (sel < 4'd11 || $isunknown(sel)) else $display("sel is %0d", sel);
  end
  // @* with a nested if and a conditional expression (9.4.2.2)
  always @* begin
    if (sel[3]) y5 = idx == 2 ? a : b;
    else if (sel[2]) y5 = ~a;
    else y5 = 4'hf;
  end
  always @* y6 = {a[1:0], b[1:0]} + arr[idx];
  initial begin
    a = 4'd3; b = 4'd5; sel = 0; idx = 0;
    arr = '{4'd1, 4'd2, 4'd3, 4'd4};
    #1 $display("%0d %0d %0d %0d %0d %0d n=%0d", y1, y2, y3, y4, y5, y6, n);
    arr[2] = 4'd9;
    #1 $display("%0d %0d %0d %0d %0d %0d n=%0d", y1, y2, y3, y4, y5, y6, n);
    sel = 4'd1;
    #1 $display("%0d %0d %0d %0d %0d %0d n=%0d", y1, y2, y3, y4, y5, y6, n);
    a = 4'd12; idx = 2;
    #1 $display("%0d %0d %0d %0d %0d %0d n=%0d", y1, y2, y3, y4, y5, y6, n);
    b = 4'd9; sel = 4'd10;
    #1 $display("%0d %0d %0d %0d %0d %0d n=%0d", y1, y2, y3, y4, y5, y6, n);
    sel = 4'd4; arr[2] = 4'd0;
    #1 $display("%0d %0d %0d %0d %0d %0d n=%0d", y1, y2, y3, y4, y5, y6, n);
  end
endmodule
