module top;
  parameter string P = "text";
  localparam string Q = {P, "-", {2{"ab"}}};
  localparam string R = P == "text" ? "yes" : "no";
  parameter UNTYPED = "up";
  parameter N = 5;
  string s = P;
  initial begin
    $display("%s %s %s", P, Q, R);
    $display(P);
    $display("%s %0d %0d", UNTYPED, UNTYPED, N + 1);
    $display("%s", {s, "|", Q});
    $finish(N);
  end
endmodule
