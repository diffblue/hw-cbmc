// the target scope of a bind directive is not found (23.11)
module chk; endmodule
module main(input clk);
endmodule

bind no_such_module chk c();
