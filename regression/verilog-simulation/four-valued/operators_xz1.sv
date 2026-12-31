module main;

  logic [3:0] a = 4'b01xz;
  logic u;
  bit [3:0] two;
  logic en1 = 0, en2 = 0;
  wire [3:0] bus;

  assign bus = en1 ? 4'b1010 : 4'bzzzz;
  assign bus = en2 ? 4'b0110 : 4'bzzzz;

  initial begin
    $display("bitwise %b %b %b %b", a & 4'b0011, a | 4'b0011, a ^ 4'b0011, ~a);
    $display("reduction %b %b %b", &a, |a, ^a);
    $display("logical %b %b %b", u && 1'b0, u || 1'b1, !u);
    $display("equality %b %b %b", a == a, a === a, a != 4'b1000);
    $display("shift %b %b %b", a << 1, a >> 1, a << u);
    $display("arith %b %b", a + 4'd1, 4'd3 / 4'd0);
    $display("cond %b", u ? 4'b1100 : 4'b1010);
    if(u) $display("if then"); else $display("if else");
    two = a;
    $display("two %b", two);
    #1 $display("bus %b", bus);
    en1 = 1;
    #1 $display("bus %b", bus);
    en2 = 1;
    #1 $display("bus %b", bus);
  end

endmodule
