style: |
  :root {
    --accent: #4a6cf7;
  }
  section {
    font-family: 'Avenir Next', 'Segoe UI', 'Helvetica Neue', sans-serif;
    font-size: 26px;
    line-height: 1.32;
    padding: 34px 52px;
    letter-spacing: -0.005em;
  }
  h1, h2 {
    color: #1a2540;
    letter-spacing: -0.02em;
  }
  h1 {
    font-size: 1.65em;
    margin: 0 0 0.35em;
  }
  h2 {
    font-size: 1.3em;
    border-bottom: 3px solid var(--accent);
    padding-bottom: 0.15em;
    margin: 0 0 0.45em;
  }
  h3 {
    color: var(--accent);
    font-weight: 600;
    font-size: 1.08em;
    margin: 0.45em 0 0.2em;
  }
  p, ul, ol {
    margin: 0.3em 0;
  }
  ul, ol {
    padding-left: 1.05em;
  }
  li {
    margin: 0.1em 0;
  }
  li > ul, li > ol {
    margin: 0.05em 0;
  }
  a {
    color: var(--accent);
    text-decoration: none;
  }
  blockquote {
    border-left: 5px solid var(--accent);
    background: #f4f6fd;
    border-radius: 0 10px 10px 0;
    padding: 0.4em 0.9em;
    margin: 0.45em 0;
    font-style: italic;
    font-size: 1em;
    color: #2a3550;
  }
  blockquote p {
    margin: 0.15em 0;
  }
  blockquote footer, blockquote .cite-by {
    font-style: normal;
    font-size: 0.78em;
    color: #6b7390;
    margin-top: 0.35em;
  }
  pre {
    font-size: 0.62em;
    line-height: 1.22;
    margin: 0.4em 0;
    padding: 0.55em 0.75em;
  }
  code {
    font-size: 0.86em;
  }
  table {
    font-size: 0.76em;
    margin: 0.4em 0;
  }
  th, td {
    padding: 0.22em 0.5em;
  }
  img {
    max-height: 460px;
  }
  section::after {
    color: #9aa3bd;
    font-size: 0.5em;
  }
  /* Extra-dense slide: add <!-- _class: dense --> to a slide */
  section.dense {
    font-size: 21px;
    padding: 26px 42px;
    line-height: 1.25;
  }
  section.dense pre { font-size: 0.58em; }
  section.dense table { font-size: 0.7em; }
  
