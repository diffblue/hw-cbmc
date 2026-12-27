// `" inside a macro body stands for a double quote whose contents
// undergo macro-argument substitution and macro expansion; `\`" stands
// for an escaped double quote (IEEE 1800-2017 22.5.1).
// Reduced from the UVM library (uvm_object_defines.svh).
`define str(S) `"S`"
`define phase(P, Q) `"P``Q``_phase`"
`define FOO bar
`define embedded(X) `"X `FOO`"
`define escaped(X) `"X `\`"q`\`"`"

module main;
  initial $display("%s", `str(abc));
  initial $display("%s", `phase(run, x));
  initial $display("%s", `embedded(a));
  initial $display("%s", `escaped(z));
  initial $display("%s", `str(a + b));
  // not in a macro body
  initial $display("%s", "S`");
endmodule
