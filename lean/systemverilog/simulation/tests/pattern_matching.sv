// Pattern matching (12.6): case matches, if matches, &&&, conditional
// expressions, constant, wildcard, variable and structure patterns.
module top;
  typedef struct packed { bit [3:0] hi; bit [3:0] lo; } ps;
  typedef struct { int a; int b; } us;
  ps p;
  us u;
  bit [7:0] v;
  int r;

  function automatic int cls(bit [7:0] x);
    case (x) matches
      8'd0: return 100;
      8'd1: return 200;
      8'd2: return 200;
      .y &&& (y > 8'd200): return 300 + y - 200;
      .*: return 999;
    endcase
  endfunction

  initial begin
    p = 8'h3a;
    // structure patterns: positional, named, nested wildcard
    case (p) matches
      '{4'h3, .l}: $display("pos hi=3 lo=%h", l);
      default: $display("no");
    endcase
    case (p) matches
      '{lo: .l, hi: 4'h4}: $display("wrong");
      '{lo: .l, hi: .h}: $display("named hi=%h lo=%h", h, l);
    endcase
    u = '{a: 5, b: -7};
    case (u) matches
      '{.*, 0}: $display("wrong");
      '{.x, .y} &&& (x > y): $display("unpacked x=%0d y=%0d", x, y);
    endcase
    // filter fails: next item is tried
    case (u) matches
      '{.x, .y} &&& (x < y): $display("wrong");
      '{.x, .y}: $display("second item %0d", x + y);
    endcase
    // no item matches and no default
    case (u) matches
      '{0, .y}: $display("wrong");
    endcase
    // if (e matches p) and &&&
    v = 8'd7;
    if (v matches 7) $display("if const");
    if (v matches .n &&& n > 3 &&& v matches 8'd7) $display("if chain n=%0d", n);
    else $display("wrong");
    if (v matches 8 &&& 1) $display("wrong"); else $display("else branch");
    if (p matches '{.h, .l} &&& h == 3) $display("if struct h=%0d l=%0d", h, l);
    // conditional expression
    r = v matches .m &&& m == 7 ? m + 10 : 0;
    $display("cond %0d", r);
    r = v matches 5 ? 1 : 2;
    $display("cond %0d", r);
    // pattern variables hide outer names only within the pattern's scope
    $display("%0d %0d %0d %0d", cls(0), cls(2), cls(250), cls(33));
    // casex / casez: x and z bits of a constant pattern are wildcards
    v = 8'b1010_0110;
    casez (v) matches
      8'b1010_????: $display("casez matched");
      default: $display("wrong");
    endcase
    casex (v) matches
      8'b1x1x_0xx0: $display("casex matched");
      default: $display("wrong");
    endcase
    case (v) matches
      8'b1010_???? : $display("wrong");
      default: $display("case does not treat ? as wildcard");
    endcase
  end
endmodule
