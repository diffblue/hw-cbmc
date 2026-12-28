module top;
  function automatic string quote(input string text, input int n);
    string r;
    r = text;
    for(int i = 0; i < n; i++)
      r = {"'", r, "'"};
    return r;
  endfunction
  function int is_yes(input string text);
    return text == "yes";
  endfunction
  task show(input string text);
    #1 $display("show %s", text);
  endtask
  string s;
  initial begin
    s = quote("a", 2);
    $display("%s", s);
    $display("%s %s", quote("b", 1), quote(s, 1));
    $display("%0d %0d", is_yes("yes"), is_yes(s));
    show({s, "!"});
  end
endmodule
