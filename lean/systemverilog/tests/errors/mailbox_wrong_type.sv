module m;
  mailbox #(int) mb;
  string s;
  initial begin
    mb = new;
    mb.put(s);
  end
endmodule
