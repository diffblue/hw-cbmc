// Constructs of Annex A added after differential fuzzing: non-ANSI port
// expressions (23.2.2.1), delays with several values (10.3.3), intra-
// assignment `repeat` event controls (9.4.5), omitted arguments
// (13.5.3), type keys in assignment patterns (10.9.2).
module swap(.lo(a), .hi(b), {c, d}, , q);
  input [3:0] a, b;
  output [3:0] c, d;
  output [7:0] q;
  assign c = b;
  assign d = a;
  assign q = {a, b};
endmodule

module tb;
  logic [3:0] x, y;
  wire [7:0] cd, q;
  logic clk, r;
  wire w;
  logic [7:0] v, nb;
  typedef struct packed { int m; byte n; byte o; } s_t;
  s_t s;

  swap u (x, y, cd, , q);
  assign #(2, 5) w = r;

  function automatic int f(int p = 10, int q = 20);
    return p + q;
  endfunction

  initial begin
    x = 4'h1; y = 4'h2;
    r = 1'b1;
    #1 $display("cd=%h q=%h", cd, q);
    #2 $display("t=%0t w=%b", $time, w);
    r = 1'b0;
    #4 $display("t=%0t w=%b", $time, w);
    #2 $display("t=%0t w=%b", $time, w);
    $display("%0d %0d %0d", f(, 1), f(1, ), f( , ));
    $display("a", , "b");
    s = '{byte: 8'd7, int: 3};
    $display("%0d %0d %0d", s.m, s.n, s.o);
  end

  initial begin
    clk = 0;
    forever #5 clk = ~clk;
  end

  initial begin
    v = repeat (2) @(posedge clk) 8'd42;
    $display("t=%0t v=%0d", $time, v);
    nb <= repeat (3) @(posedge clk) 8'd7;
    $display("t=%0t nb=%0d", $time, nb);
    @(posedge clk) #1 $display("t=%0t nb=%0d", $time, nb);
    #20 $display("t=%0t nb=%0d", $time, nb);
    $finish;
  end
endmodule
