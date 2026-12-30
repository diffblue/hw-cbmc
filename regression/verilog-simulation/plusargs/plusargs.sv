// $test$plusargs and $value$plusargs (21.6); the arguments are in plusargs.desc
module top;
  integer i;
  reg [15:0] r;
  real x;
  string s;
  initial begin
    // prefix match
    $display("FOO=%0d", $test$plusargs("FOO"));
    $display("FO=%0d", $test$plusargs("FO"));
    $display("FOOBAR=%0d", $test$plusargs("FOOBAR"));
    $display("VAL=%0d", $test$plusargs("VAL="));
    $display("BAR=%0d", $test$plusargs("BAR"));
    $display("empty=%0d", $test$plusargs(""));
    // each format
    i = 0;
    $display("d: %0d %0d", $value$plusargs("VAL=%d", i), i);
    $display("neg: %0d %0d", $value$plusargs("NEG=%d", i), i);
    $display("o: %0d %0d", $value$plusargs("OCT=%o", i), i);
    $display("h: %0d %h", $value$plusargs("HEX=%h", r), r);
    $display("x: %0d %h", $value$plusargs("HEX=%x", r), r);
    $display("hxz: %0d %h", $value$plusargs("HXZ=%h", r), r);
    $display("b: %0d %b", $value$plusargs("BIN=%b", r), r);
    $display("e: %0d %g", $value$plusargs("REAL=%e", x), x);
    $display("f: %0d %g", $value$plusargs("REAL=%f", x), x);
    $display("g: %0d %g", $value$plusargs("EXP=%g", x), x);
    $display("s: %0d %s", $value$plusargs("NAME=%s", s), s);
    $display("width: %0d %0d", $value$plusargs("VAL=%1d", i), i);
    $display("zero width: %0d %0d", $value$plusargs("VAL=%0d", i), i);
    // first match wins
    $display("first: %0d %0d", $value$plusargs("DUP=%d", i), i);
    // no match: the variable is unchanged
    i = 7;
    $display("none: %0d %0d", $value$plusargs("NOPE=%d", i), i);
    $display("bad: %0d %0d", $value$plusargs("NAME=%d", i), i);
    $display("no format: %0d %0d", $value$plusargs("VAL=", i), i);
    // a string into a vector
    $display("s->r: %0d %s", $value$plusargs("NAME=%s", r), r);
    // the plusargs after --
    $display("AFTER=%0d", $test$plusargs("AFTER"));
  end
endmodule
