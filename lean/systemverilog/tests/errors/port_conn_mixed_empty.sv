module s(input a, b); endmodule
module m; logic a, b; s u (.a(a), , .b(b)); endmodule
