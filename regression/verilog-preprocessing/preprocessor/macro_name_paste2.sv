// Actual arguments are substituted in the name of a macro that is used
// in macro text, and `` joins the parts of the name (1800-2017 22.5.1).
`define foo 7
`define a_1b(x) x+2
`define A 1
`define B 2
`define whole(N) `N
`define prefix(N) `N``oo
`define digit(N) `a_``N``b(5)
`define separator(N) `A``+N
`define adjacent `A`B
`define nested(N) `whole(f``N)

module main;
  initial begin
    $display("whole %0d", `whole(foo));
    $display("prefix %0d", `prefix(f));
    $display("digit %0d", `digit(1));
    $display("separator %0d", `separator(3));
    $display("adjacent %0d", `adjacent);
    $display("nested %0d", `nested(oo));
  end
endmodule
