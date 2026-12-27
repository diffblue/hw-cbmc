// Time units and precisions (3.14, 22.7): `timescale, timeunit and
// timeprecision, time literals (5.8), the rounding of delays to the
// precision of their scope, the global precision (3.14.3), $time, $stime,
// $realtime in the time unit of the caller (20.3), %t and $timeformat
// (20.4.3), $printtimescale (20.4.2).
timeunit 100ps / 10ps;    // the compilation unit (3.14.2.3 c)
package pk;
  timeunit 1us / 1ns;
  task automatic wt();
    #1.5 $display("pk %t %0d %f", $realtime, $time, $realtime);
  endtask
endpackage
// the example of 20.3.1: 1.55 is 16 ns; $time is 1.6 rounded to 2
`timescale 10ns / 1ns
module test;
  logic set;
  parameter p = 1.55;
  initial begin
    $monitor($time, , "set=", set, " rt=%0.2f", $realtime, " st=", $stime);
    #p set = 0;
    #p set = 1;
  end
endmodule
`timescale 1ps / 1ps
module other;
  initial begin
    #2500 $display("other %t %0t %d %f", $time, $time, $time, $realtime);
    $printtimescale;
    $printtimescale(test);
    $timeformat(-9, 3, " ns", 12);
    $display("[%t] [%0t] [%10t]", $realtime, $time, $time);
    $timeformat(-12, 0, "", 5);
    $display("[%t]", $time);
    $timeformat;
    $display("[%t]", $time);
  end
endmodule
module mid;
  timeunit 1ns / 100ps;
  // 2.75 ns is 2.8 ns at the precision 100 ps; 1 ps and 0.04 ns are 0
  initial begin
    #2.75 $display("mid %t %0d %f %f", $time, $time, $realtime, 2.75ns);
    #1ps $display("mid2 %f", $realtime);
    #0.04 $display("mid3 %f", $realtime);
  end
endmodule
module unitonly;
  timeunit 1us;           // the precision of the `timescale (1 ps)
  initial begin #1.5 $display("unitonly %f", $realtime); $printtimescale; end
endmodule
// a parameter value is a real number in the unit of the instantiating
// module; the delay is in the unit of the instance
`timescale 1ns / 1ps
module top;
  import pk::*;
  parameter realtime D = 2.5ns;
  sub #(.D(1.25ns)) s1();
  sub #(.D(D)) s2();
  initial begin
    #(D + 5000) $display("top D=%f %t", D, $realtime);
    wt();
    $display("top after %t %0d", $realtime, $time);
    $display("unit fn %0d", ufn());
  end
endmodule
// parameter values given in the unit of the instantiating module (1 ps)
`timescale 1ps / 1ps
module ovtop;
  localparam realtime L = 2ns;
  sub #(.D(1.25ns)) s3();
  sub #(.D(L)) s4();
  initial #L $display("ovtop %t L=%f", $realtime, L);
endmodule
`resetall
// the unit of the compilation unit (100ps / 10ps)
module sub;
  parameter realtime D = 1ns;
  initial begin
    #(D + 10000) $display("%m D=%f %t", D, $realtime);
    $printtimescale;
  end
endmodule
function automatic int ufn(); return $time; endfunction
