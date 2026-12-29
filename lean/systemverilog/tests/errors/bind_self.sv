// binding a module into itself: the new instance would be a target of
// the directive (23.11)
module main(input clk);
endmodule

bind main main m();
