// The arguments of $finish, $stop and $fatal: any integral finish number
// (20.2, 20.10), and strings that start the message of $fatal.
module m;
  parameter string MSG = "text";
  string s;
  int k;
  initial begin
    $finish(3);
    $stop(k);
    $fatal(3, "text");
    $fatal(-1);
    $fatal(k, "text");
    $fatal("text %0d", k);
    $fatal({"text ", "%0d"}, k);
    $fatal($sformatf("text %0d", k));
    $fatal({"text ", s});
    $fatal(MSG);
    $fatal(s, k);
    assert (k == 0) else $fatal(MSG);
  end
endmodule
