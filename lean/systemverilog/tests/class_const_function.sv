// Static class methods as constant functions (13.4.3, 13.8): calls
// `C::f(...)`, `C#(...)::f(...)`, `P::C#(...)::f(...)`, through typedefs,
// base classes and nested classes, and unqualified in the class.  Each
// `c` array has size 1 if its condition holds, and an illegal size -1
// otherwise.
package cfp;
  localparam int Off = 100;
  function automatic int add_off(int x);
    return x + Off;
  endfunction
  virtual class plib #(parameter int N = 2);
    static function int scaled(int x);
      return add_off(x * N);
    endfunction
  endclass
endpackage

class K;
  localparam int Q = 7;
  static function automatic int fact(int n);
    return n <= 1 ? 1 : n * fact(n - 1);
  endfunction
endclass

class B #(parameter int P = 1);
  static function int bp();
    return P * 10;
  endfunction
endclass

class D extends B #(3);
endclass

class tp #(type T = int);
  static function int w();
    return $bits(T);
  endfunction
endclass

class outer;
  class inner;
    static function int nine();
      return 9;
    endfunction
  endclass
endclass

virtual class util #(parameter int W = 8);
  localparam int H = W / 2;
  localparam int L = clog2(W);
  static function int clog2(int unsigned n);
    int r = 0;
    while ((1 << r) < n) r++;
    return r;
  endfunction
  static function int width();
    return W + H + clog2(W);
  endfunction
endclass

typedef util#(32) u32;

// the example of 13.8
virtual class Cdec #(parameter DECODE_W, parameter ENCODE_W = $clog2(DECODE_W));
  static function logic [ENCODE_W-1:0] ENCODER_f(input logic [DECODE_W-1:0] DecodeIn);
    ENCODER_f = '0;
    for (int i = 0; i < DECODE_W; i++) begin
      if (DecodeIn[i]) begin
        ENCODER_f = i[ENCODE_W-1:0];
        break;
      end
    end
  endfunction
  static function logic [DECODE_W-1:0] DECODER_f(input logic [ENCODE_W-1:0] EncodeIn);
    DECODER_f = '0;
    DECODER_f[EncodeIn] = 1'b1;
  endfunction
endclass

module class_const_function #(parameter int N = 4);
  import cfp::*;
  `define CHECK(n, c) bit n [(c) ? 1 : -1];
  localparam int A = util#(16)::clog2(1000);
  `CHECK(c1, A == 10)
  `CHECK(c2, util#(16)::width() == 28)
  `CHECK(c3, util#()::width() == 15 && util#(8)::width() == 15)
  `CHECK(c4, util#(N)::width() == N + N/2 + $clog2(N))
  `CHECK(c5, u32::clog2(33) == 6 && u32::L == 5)
  `CHECK(c6, K::fact(5) == 120)
  `CHECK(c7, cfp::plib#(3)::scaled(2) == 106 && plib#()::scaled(1) == 102)
  `CHECK(c8, D::bp() == 30 && B#(2)::bp() == 20)
  `CHECK(c9, tp#(byte)::w() == 8 && tp#(logic [11:0])::w() == 12 && tp#()::w() == 32)
  `CHECK(c10, outer::inner::nine() == 9)
  localparam E = Cdec#(8)::ENCODER_f(8'b0100_0000);
  localparam Dc = Cdec#(4)::DECODER_f(2'b11);
  `CHECK(c12, E == 6 && $bits(E) == 3 && Dc == 4'b1000 && $bits(Dc) == 4)
  logic [util#(N*4)::clog2(N*4)-1:0] r;
  `CHECK(c11, $bits(r) == $clog2(N*4))
  if (util#(N)::clog2(N) == 2) begin : g
    logic x;
  end
endmodule

module class_const_function_top;
  class_const_function #(.N(64)) t();
endmodule

// a class declared in a module: a static function that calls a function
// of the module and uses a parameter of the module, in each
// parameterization of the module
module class_const_function_local #(parameter int P = 3);
  function automatic int dbl(int x); return 2 * x; endfunction
  class L #(parameter int Q = 1);
    localparam int Z = P + Q;
    static function int f(int x);
      return dbl(x) + P + Q;
    endfunction
  endclass
  localparam int R = L#(10)::f(1);
  bit a [R == P + 12 ? 1 : -1];
  bit b [L#()::f(1) == P + 3 ? 1 : -1];
  bit c [L#(10)::Z == P + 10 ? 1 : -1];
endmodule

module class_const_function_local_top;
  class_const_function_local #(5) u1();
  class_const_function_local u2();
endmodule

// static functions in the declarations of the class: default arguments,
// return types and typedefs
class class_const_function_U #(parameter int W = 8);
  static function int lg(int n = W);
    return $clog2(n);
  endfunction
  static function logic [lg()-1:0] g();
    return '1;
  endfunction
  typedef logic [lg(W*4)-1:0] t;
endclass

module class_const_function_decls;
  typedef class_const_function_U#(16)::t t16;
  bit a [$bits(class_const_function_U#(16)::g()) == 4 ? 1 : -1];
  bit b [$bits(t16) == 6 ? 1 : -1];
  bit c [class_const_function_U#(16)::lg() == 4 && class_const_function_U#()::lg(2) == 1 ? 1 : -1];
endmodule
