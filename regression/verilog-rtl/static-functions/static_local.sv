// The locals of a static function are static (6.21, 13.4.2): 'k' keeps
// its value between calls; the initializer of 'm' is executed once, at
// time 0 (the initial value of its register), not at each call.  A local
// declared automatic in a static function, and the locals of an automatic
// function, are fresh at each call (they are 0 when read before written).
// A static variable that every call writes before it reads it (the
// formal 'a', the result of 'f3') is a temporary.  A constant function
// call (13.4.3) does not see the values of previous calls: Q1 and Q2 are
// both 1.
module static_local(input logic clk, output bit [3:0] y1, y2, y3, y4, y5, output int q);
  function bit [3:0] f1(); static bit [3:0] k; k++; return k; endfunction
  function bit [3:0] f2(); static bit [3:0] m = 4'd10; m = m + 4'd1; return m; endfunction
  function bit [3:0] f3(input bit [3:0] a);
    automatic bit [3:0] t;
    t++;
    return t + a;
  endfunction
  function automatic bit [3:0] f4();
    bit [3:0] b;
    b++;
    return b;
  endfunction
  function int fc(); static int c; c++; return c; endfunction
  localparam int Q1 = fc(), Q2 = fc();
  assign q = Q1 + Q2;
  always @(posedge clk) begin
    y1 <= f1();
    y2 <= f2();
    y3 <= f3(4'd2);
    y4 <= f4();
    begin : blk
      static bit [3:0] s;
      s = f1();
      y5 <= s;
    end
  end
endmodule
