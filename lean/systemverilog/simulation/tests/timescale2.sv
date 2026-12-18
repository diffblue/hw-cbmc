// Time units (3.14) beyond what Icarus Verilog supports: package
// subroutines called with `::`, `1step` (the global precision, 3.14.3),
// $printtimescale of $root (20.4.2), the charge decay time of a `trireg`
// in the unit of the module (28.16.2), a time literal as the default of a
// parameter port (Icarus Verilog 13 evaluates it as 0).
timeunit 100ps / 10ps;
package pk;
  timeunit 1us / 1ns;
  task automatic wt(); #1.5 $display("pk %t %0d", $realtime, $time); endtask
endpackage
`timescale 1ns / 1fs
module top #(parameter realtime P = 2.5ns);
  trireg (small) #(0, 0, 3) t;    // the charge decays after 3 ns
  logic d = 1, en = 1;
  bufif1 (t, d, en);
  initial begin
    $printtimescale($root);
    $printtimescale(top);
    #1step $display("step %t %f", $realtime, $realtime);
    pk::wt();
    en = 0;
    #2.9 $display("t=%b %v %t", t, t, $realtime);
    #0.2 $display("t=%b %v %t", t, t, $realtime);
    #P $display("P=%f %t", P, $realtime);
  end
endmodule
