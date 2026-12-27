-- IEEE 1076-2008 12.1 and 12.3: a statement label is implicitly declared
-- at the end of the declarative part of the innermost enclosing process;
-- two statements of a process with the same label are homographs.
entity duplicate_sequential_label is
  port(a : in bit);
end;
architecture rtl of duplicate_sequential_label is
begin
  process(a)
  begin
    l1: assert a = '1';
    l1: assert a = '0'; -- illegal: l1 is already declared
  end process;
end;
