// `" and `""" regions (22.5.1): the result is a finished string literal
// that is not scanned again for macro usages; macro usages written in the
// region itself are expanded before the quotes are added
`define x XX
`define W(p) `"p x`"
`define T(p) `"""p `x`"""
`define ID(a) a
`define F(a, b=B) [a|b]
module stringify;
  initial $display(`W("s `x"));
  initial $display(`W(`x));
  initial $display(`T("s `x"));
  initial $display(`ID(`W("s `x")));
  initial $display(`F(`W("a, b")));
// a region made by a macro in an actual argument: commas inside do not
// separate arguments
`define G `F(`"a,b`")
  initial $display(`G);
`define home(filename) `"/home/mydir/filename`"
  initial $display(`ID(`home(my`x)));
// a `define in an expansion keeps the region
`define MKDEF(n) `define n `"`x "q" `x`"
`MKDEF(DEFD)
  initial $display(`DEFD);
endmodule
