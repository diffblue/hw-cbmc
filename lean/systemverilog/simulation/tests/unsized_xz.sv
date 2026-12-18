// Unsized based literals whose leftmost bit is x or z are extended with x
// or z to the size of the expression (5.7.1).
module top;
  localparam logic [39:0] P = 'dz;
  initial begin
    $display("%h", P);
    $display("%b", 68'hx_xxxxxxxx_xxxxxxxx === 'dX);
    $display("%b", 40'hzz_zzzzzzzz === 'bz);
    $display("%b", 40'h00_0000000x === 'hx);
    $display("%h", 36'h0 | 'h1z);
  end
endmodule
