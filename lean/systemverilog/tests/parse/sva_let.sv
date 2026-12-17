module sva_let(input logic clk, a, b, input int d);
  let eq(x, int y = 1) = x == y;
  sequence s;
    int v = 0;
    (a, v += d, $display(v)) ##1 first_match(b, v++);
  endsequence
  initial begin
    @s;
    expect (@(posedge clk) s) else $error("e");
  end
endmodule
