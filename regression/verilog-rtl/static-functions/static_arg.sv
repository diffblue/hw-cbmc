// The formals of a static task or function are static variables (13.3.2,
// 13.4.2).  An input is written by every call before the body runs, so its
// value from a previous call is never read: 'twice.a' is a temporary.  An
// output is not written when the call starts: 'acc.o' keeps the value of
// the previous call, here also of the call in the other branch, and is
// copied out to the actual at the end.
module static_arg(input logic clk, input logic sel, output bit [3:0] s, r, w);
  task acc(input bit [3:0] d, output bit [3:0] o);
    o = o + d;
  endtask
  function bit [3:0] twice(input bit [3:0] a);
    a = a + a;
    return a;
  endfunction
  always @(posedge clk) begin
    if (sel) acc(4'd1, s);
    else acc(4'd2, r);
    w <= twice(s);
  end
endmodule
