module top;
  integer a, g;
  reg [7:0] r;
  reg signed [7:0] s;
  reg [99:0] w;
  initial begin
    a = 0 - 2;
    $display("a & 7 = %d", a & 7);
    g = a & 7;
    $display("g = %d", g);
    g = a | 1;
    $display("a | 1 = %d", g);
    g = a ^ 5;
    $display("a ^ 5 = %d", g);
    g = ~a;
    $display("~a = %d", g);
    g = ~g;
    $display("~~a = %d", g);

    // the result has the width of the expression
    r = 8'h0f;
    r = ~r;
    $display("~r = %d", r);
    r = r ^ 8'hff;
    $display("r ^ 8'hff = %d", r);
    s = 0 - 1;
    g = s & 8'hf0;
    $display("s & 8'hf0 = %d", g);

    // wider than 64 bits
    w = 0;
    w = ~w;
    $display("~w = %d", w);
  end
endmodule
