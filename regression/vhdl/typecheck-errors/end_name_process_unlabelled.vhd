-- IEEE 1076-2008 11.3: a label may appear at the end of a process
-- statement only if the process has a label, which it shall repeat.
entity end_name_process_unlabelled is
  port(a : in bit; o : out bit);
end;
architecture rtl of end_name_process_unlabelled is
begin
  process(a)
  begin
    o <= a;
  end process p1; -- illegal: the process has no label
end;
