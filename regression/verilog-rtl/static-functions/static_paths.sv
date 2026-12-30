// Static variables that a call writes on some paths only keep their
// values on the others (13.3.2, 13.4.2): svsynth makes them of signals.
// 'f1' writes 'k' only if c is 1; 'f2' writes its result variable in the
// items 0 and 1 of a case without default.  The other calls return the
// value of the previous call.
module static_paths(input logic clk, input bit c, input bit [1:0] s, input bit [3:0] a,
                    output bit [3:0] y1, y2);
  function bit [3:0] f1(input bit c, input bit [3:0] v);
    static bit [3:0] k;
    if (c) k = v;
    return k;
  endfunction
  function bit [3:0] f2(input bit [1:0] s, input bit [3:0] v);
    case (s)
      2'd0: f2 = v;
      2'd1: f2 = v + 4'd1;
    endcase
  endfunction
  always_ff @(posedge clk) begin
    y1 <= f1(c, a);
    y2 <= f2(s, a);
  end
endmodule
